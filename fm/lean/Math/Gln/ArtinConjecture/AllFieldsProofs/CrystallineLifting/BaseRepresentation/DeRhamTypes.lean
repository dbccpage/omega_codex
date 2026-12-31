import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BaseRepresentation.CyclotomicQuadraticField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft
variable {p : ℕ} [Fact p.Prime]

theorem h0_open (C : Const p) : IsOpen ((H0 p : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
  show IsOpen (((K0 p).fixingSubgroup : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p))
  rw [UnramifiedQuadraticCyclotomic.k0_eq C]
  haveI : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem mem_h0 (C : Const p) (δ : PadicHodge.Γ p) : δ ∈ H0 p ↔ δ (C.B.j C.B.root) = C.B.j C.B.root := by
  show δ ∈ (K0 p).fixingSubgroup ↔ _
  rw [UnramifiedQuadraticCyclotomic.k0_eq C]; exact UnramifiedQuadraticCyclotomic.mem_fixingSubgroup_quadraticField_iff_fixes_sqrtNegD C

theorem le_h0 {C : Const p} {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) : (𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)) ≤ H0 p := by
  show 𝒦.fixingSubgroup ≤ (K0 p).fixingSubgroup
  rw [UnramifiedQuadraticCyclotomic.k0_eq C]; exact IntermediateField.fixingSubgroup_le h

open Classical in
def htP (C : Const p) (w : ℕ) (j : Fin C.N) (δ : PadicHodge.Γ p) : ℤ :=
  -C.h j - (if j = Fin.last _ ∧ δ (C.B.j C.B.root) = C.B.j C.B.root then (w:ℤ) else 0)

open Classical in
def tu (E : PField p) (x : (Qp p)ˣ) : (PadicHodge.OE E)ˣ :=
  if h : ∃ y : (PadicHodge.OE E)ˣ, ((y : PadicHodge.OE E) : PadicHodge.Qp p) = x then h.choose else 1

open Classical in
def tm {n : ℕ} (E : PField p) (X : GL (Fin n) (Qp p)) : GL (Fin n) (PadicHodge.OE E) :=
  if h : ∃ Y : GL (Fin n) (PadicHodge.OE E), Y.val.map Subtype.val = X.val then h.choose else 1

theorem deRhamType_of_hasHT {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : LRep p n} (hc : Crys H ρ) (δ : PadicHodge.Γ p) (w : Fin n → ℤ)
    (hT : HasHT H ρ δ (Finset.univ.val.map w)) : PhiModuleTheory.T.DBs ρ δ w := by
  have hd := PadicHodge.W.deRham_of_crystalline hc
  obtain ⟨v, hv⟩ := PhiModuleTheory.T.DeRhamEigenbasisOfInvariant.exists_dBs_of_deR hd δ
  have h1 := PadicHodge.W.HasWeightEigenbasis₂.has (PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hv) hd.1
  obtain ⟨π, e⟩ := PeriodModule.LinearWeightUniqueness.exists_perm_of_multiset_eq v w (PeriodModule.LinearWeightUniqueness.ht_uniq h1 hT)
  rw [e]; exact PeriodModule.LinearWeightUniqueness.deRhamBasis_comp_perm ρ δ v π hv

theorem deRhamType_character_of_crys_of_hasHodgeTate {H : Subgroup (PadicHodge.Γ p)} {χ : PadicHodge.Γ p → (Qp p)ˣ} (hc : Crys H (dgL fun _ : Fin 1 => χ))
    (δ : PadicHodge.Γ p) (k : ℤ) (hT : HasHT H (dgL fun _ : Fin 1 => χ) δ {k}) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 χ) δ ![k] :=
  deRhamType_of_hasHT hc δ ![k] (by simpa using hT)

theorem deRhamType_cyclotomicCharacter (δ : PadicHodge.Γ p) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (PadicHodge.epsL (p := p))) δ ![-1] :=
  deRhamType_character_of_crys_of_hasHodgeTate (PadicHodge.V.eps_crys (PadicHodge.local_admissibility_laws p)).1 δ (-1) ((PadicHodge.V.eps_crys (PadicHodge.local_admissibility_laws p)).2 δ)

theorem deRhamType_character_pow (ψ : PadicHodge.Γ p → (Qp p)ˣ) (δ : PadicHodge.Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w]) (n : ℕ) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (fun g => ψ g ^ n)) δ ![(n : ℤ) * w] := by
  induction n with
  | zero =>
    have e : (fun g => ψ g ^ 0) = (1 : PadicHodge.Γ p → (Qp p)ˣ) := funext fun g => pow_zero _
    rw [e, Nat.cast_zero, zero_mul]; exact PeriodModule.CharacterProductWeights.deRham_weight_trivial_char δ
  | succ n ih =>
    have e : (fun g => ψ g ^ (n + 1)) = (fun g => ψ g ^ n) * ψ := funext fun g => pow_succ _ _
    rw [e, show ((n + 1 : ℕ) : ℤ) * w = (n : ℤ) * w + w by push_cast; ring]
    exact PeriodModule.PeriodDataCongruence.deRhamBasis_character_mul _ _ δ _ _ ih h

theorem deRhamType_character_zpow (ψ : PadicHodge.Γ p → (Qp p)ˣ) (δ : PadicHodge.Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w]) (k : ℤ) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (fun g => ψ g ^ k)) δ ![k * w] := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using deRhamType_character_pow ψ δ w h n
  · have e : (fun g => ψ g ^ (-(n : ℤ))) = (fun g => ψ g ^ n)⁻¹ :=
      funext fun g => by simp [zpow_neg]
    rw [e, neg_mul]
    exact PeriodModule.PeriodDataCongruence.deRhamBasis_character_inv _ δ _ (deRhamType_character_pow ψ δ w h n)

variable {C : Const p} {χ : PadicHodge.Γ p → (Qp p)ˣ} {u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ}

theorem deRhamType_of_unramified {z : Qp p} {v : PadicHodge.Γ p → (Qp p)ˣ} (hu : IsUnr v z) (δ : PadicHodge.Γ p) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 v) δ ![0] := by
  have h := PadicHodge.crystalline_weight_zero_of_unramified p 1 (H0 p) _ hu.rep fun g hg hd => by
    apply Units.ext
    ext i j
    simp [dgL, hu.inert g hg hd, Subsingleton.elim i j]
  exact PeriodModule.NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified h.1 h.2 δ

open Classical in
theorem deRhamType_character_of_isChi (hχ : IsChi χ) (C : Const p) (δ : PadicHodge.Γ p) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 χ) δ ![if δ (C.B.j C.B.root) = C.B.j C.B.root then -1 else 0] := by
  refine deRhamType_character_of_crys_of_hasHodgeTate hχ.crys δ _ ?_
  have h := hχ.ht δ
  simp only [mem_h0 C δ] at h
  convert h using 3

theorem deRhamType_psi_character (hχ : IsChi χ) (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ) (j : Fin C.N)
    (δ : PadicHodge.Γ p) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (twistedOrdinaryCharacter C χ u w j)) δ ![htP C w j δ] := by
  classical
  have h1 := PeriodModule.PeriodDataCongruence.deRhamBasis_character_mul _ _ δ _ _ (deRhamType_character_zpow _ δ _ (deRhamType_cyclotomicCharacter δ) (C.h j)) (deRhamType_of_unramified (hu j) δ)
  by_cases hj : j = Fin.last _
  · have h2 := PeriodModule.PeriodDataCongruence.deRhamBasis_character_mul _ _ δ _ _ h1 (deRhamType_character_pow _ δ _ (deRhamType_character_of_isChi hχ C δ) w)
    have e : twistedOrdinaryCharacter C χ u w j = (fun g => PadicHodge.epsL g ^ C.h j) * u j * fun g => χ g ^ w :=
      funext fun g => by unfold twistedOrdinaryCharacter; rw [if_pos hj]; rfl
    rw [e]
    convert h2 using 2
    unfold htP
    by_cases hd : δ (C.B.j C.B.root) = C.B.j C.B.root
    · rw [if_pos ⟨hj, hd⟩, if_pos hd]; ring
    · rw [if_neg (fun h => hd h.2), if_neg hd]; ring
  · have e : twistedOrdinaryCharacter C χ u w j = (fun g => PadicHodge.epsL g ^ C.h j) * u j :=
      funext fun g => by unfold twistedOrdinaryCharacter; rw [if_neg hj, mul_one]; rfl
    rw [e]
    convert h1 using 2
    unfold htP
    rw [if_neg (fun h => hj h.1)]; ring

def G0 (p : ℕ) [Fact p.Prime] : Subgroup (Qp p)ˣ where
  carrier := {x | (x : Qp p) ∈ K0 p ∧ ‖(x : Qp p)‖ = 1}
  one_mem' := ⟨by simpa using (K0 p).one_mem, by simp⟩
  mul_mem' {x y} hx hy := ⟨by simpa using (K0 p).mul_mem hx.1 hy.1, by simp [norm_mul, hx.2, hy.2]⟩
  inv_mem' {x} hx := ⟨by simpa using (K0 p).inv_mem hx.1, by simp [norm_inv, hx.2]⟩

theorem eps_mem (g : PadicHodge.Γ p) : PadicHodge.epsL g ∈ G0 p := by
  refine ⟨?_, ?_⟩
  · simp only [PadicHodge.epsL, Units.coe_map]
    rw [show ∀ a : ℤ_[p], (algebraMap ℤ_[p] (Qp p)).toMonoidHom a = algebraMap ℚ_[p] (Qp p) (a : ℚ_[p]) from fun a => rfl]
    exact (K0 p).algebraMap_mem _
  · simp only [PadicHodge.epsL, Units.coe_map]
    refine (PadicHodge.norm_algebraMap_padicInt₆ _).trans ?_
    exact PadicInt.norm_units _

theorem rep_norm {v : PadicHodge.Γ p → (Qp p)ˣ} {H : Subgroup (PadicHodge.Γ p)} (h : IsRepL H (dgL fun _ : Fin 1 => v))
    {g : PadicHodge.Γ p} (hg : g ∈ H) : ‖(v g : Qp p)‖ = 1 := by
  have hi := EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne h
  have le : ∀ a ∈ H, ‖(v a : Qp p)‖ ≤ 1 := fun a ha => by simpa [dgL] using hi a ha 0 0
  have hm : ∀ a ∈ H, ∀ b ∈ H, (v (a * b) : Qp p) = v a * v b := fun a ha b hb => by
    have := congrArg (fun X : GL (Fin 1) (Qp p) => X.val 0 0) (h.2.1 a ha b hb)
    simpa [dgL, Matrix.mul_apply] using this
  have h1 : (v 1 : Qp p) = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left₀ (Units.ne_zero _)).1 this.symm
  have := hm g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  have e := congrArg norm this.symm
  rw [norm_mul, norm_one] at e
  nlinarith [le g hg, le _ (H.inv_mem hg), norm_nonneg (v g : Qp p), norm_nonneg (v g⁻¹ : Qp p)]

theorem psi_mem (hχ : IsChi χ) (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ) (j : Fin C.N)
    {g : PadicHodge.Γ p} (hg : g ∈ H0 p) : twistedOrdinaryCharacter C χ u w j g ∈ G0 p := by
  have a : u j g ∈ G0 p := ⟨(hu j).val g hg, rep_norm (hu j).rep hg⟩
  have b : χ g ∈ G0 p := ⟨hχ.val g hg, rep_norm hχ.crys.1 hg⟩
  have c : ∀ m : ℕ, (if j = Fin.last _ then χ g ^ m else 1) ∈ G0 p := fun m => by
    split_ifs
    · exact (G0 p).pow_mem b m
    · exact (G0 p).one_mem
  exact (G0 p).mul_mem ((G0 p).mul_mem ((G0 p).zpow_mem (eps_mem g) _) a) (c w)

variable {E : PField p}

theorem coe_integralUnit_of_mem (hE : K0 p ≤ E) {x : (Qp p)ˣ} (hx : x ∈ G0 p) : (((tu E x : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = x := by
  have m1 : (x : Qp p) ∈ PadicHodge.OE E := ⟨hE hx.1, hx.2.le⟩
  have hi := (G0 p).inv_mem hx
  have m2 : ((x⁻¹ : (Qp p)ˣ) : Qp p) ∈ PadicHodge.OE E := ⟨hE hi.1, hi.2.le⟩
  have he : ∃ y : (PadicHodge.OE E)ˣ, ((y : PadicHodge.OE E) : PadicHodge.Qp p) = x :=
    ⟨⟨⟨_, m1⟩, ⟨_, m2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, rfl⟩
  unfold tu
  rw [dif_pos he]
  exact he.choose_spec

theorem deRhamType_character_prod (C : Const p) (hE : K0 p ≤ E) (hχ : IsChi χ) {u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w i : ℕ) (δ : PadicHodge.Γ p) :
    PhiModuleTheory.T.DBs (PeriodModule.chL (fun g => tu E (∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (Equiv.swap 0 (Fin.last _) l) g else 1))) δ
      ![∑ l : Fin C.N, if l.val < i then htP C w (Equiv.swap 0 (Fin.last _) l) δ else 0] := by
  let f : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ := fun l => if l.val < i then twistedOrdinaryCharacter C χ u w (Equiv.swap 0 (Fin.last _) l) else 1
  have hf : ∀ l, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (f l)) δ ![if l.val < i then htP C w (Equiv.swap 0 (Fin.last _) l) δ else 0] := fun l => by
    by_cases h : l.val < i
    · simp only [f, if_pos h]; exact deRhamType_psi_character hχ hu w _ δ
    · simp only [f, if_neg h]; exact PeriodModule.CharacterProductWeights.deRham_weight_trivial_char δ
  refine PeriodModule.PeriodDataCongruence.deRhamBasis_of_eqOn_open (H0 p) (h0_open C) _ _ δ _ (fun g hg => ?_)
    (PeriodModule.CharacterProductWeights.dbs_prod_characters f δ _ hf Finset.univ)
  have e : (∏ l, f l) g = ∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w (Equiv.swap 0 (Fin.last _) l) g else 1 := by
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun l _ => by simp only [f]; split_ifs <;> rfl
  have hm : (∏ l, f l) g ∈ G0 p := by
    rw [e]
    refine (G0 p).prod_mem fun l _ => ?_
    split_ifs
    · exact psi_mem hχ hu w _ hg
    · exact (G0 p).one_mem
  have hv := coe_integralUnit_of_mem (E := E) hE hm
  apply Units.ext
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [PeriodModule.chL, SemistableCompatibility.ch1, PadicHodge.dgL, ← e]
  simpa using hv

theorem rho_spec {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {V : LRep p n} (hV : IsRepL H V)
    (hval : ∀ g ∈ H, ∀ i j, (V g).val i j ∈ E) (h1 : ∀ g ∈ H, ∀ i j, ‖((V g).val - 1) i j‖ ≤ ‖(p : Qp p)‖)
    {g : PadicHodge.Γ p} (hg : g ∈ H) :
    PadicHodge.toL (fun x => tm E (V x)) g = V g ∧ ∀ a b, (p : PadicHodge.OE E) ∣ ((tm E (V g)).val - 1) a b := by
  have hle : ∀ x ∈ H, ∀ i j, ‖(V x).val i j‖ ≤ 1 := fun x hx i j => by
    have a := h1 x hx i j
    have b : ‖(1 : Matrix (Fin n) (Fin n) (Qp p)) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have c := UnramifiedQuadraticCyclotomic.norm_add_le_max_cyclotomic (((V x).val - 1) i j) ((1 : Matrix (Fin n) (Fin n) (Qp p)) i j)
    rw [Matrix.sub_apply, sub_add_cancel] at c
    exact c.trans (max_le (a.trans UnramifiedQuadraticCyclotomic.p_lt.le) b)
  let M : ∀ x ∈ H, Matrix (Fin n) (Fin n) (PadicHodge.OE E) := fun x hx =>
    Matrix.of fun i j => ⟨(V x).val i j, hval x hx i j, (hle x hx i j)⟩
  have hM : ∀ x hx, (M x hx).map Subtype.val = (V x).val := fun x hx => rfl
  have h1' : V 1 = 1 := by
    have := hV.2.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact left_eq_mul.1 this
  have inj : Function.Injective fun X : Matrix (Fin n) (Fin n) (PadicHodge.OE E) => X.map Subtype.val :=
    Matrix.map_injective Subtype.val_injective
  have hmul : ∀ x y hx hy, x * y = 1 → M x hx * M y hy = 1 := fun x y hx hy e => inj (by
    show (M x hx * M y hy).map (PadicHodge.OE E).val = (1 : Matrix (Fin n) (Fin n) (PadicHodge.OE E)).map (PadicHodge.OE E).val
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    show (V x).val * (V y).val = 1
    rw [← Units.val_mul, ← hV.2.1 x hx y hy, e, h1']; rfl)
  have he : ∃ Y : GL (Fin n) (PadicHodge.OE E), Y.val.map Subtype.val = (V g).val :=
    ⟨⟨M g hg, M g⁻¹ (H.inv_mem hg), hmul g g⁻¹ hg (H.inv_mem hg) (mul_inv_cancel g), hmul g⁻¹ g (H.inv_mem hg) hg (inv_mul_cancel g)⟩, rfl⟩
  have hs : (tm E (V g)).val.map Subtype.val = (V g).val := by
    unfold tm
    rw [dif_pos he]
    exact he.choose_spec
  refine ⟨Units.ext hs, fun a b => ?_⟩
  have hab : ((((tm E (V g)).val - 1) a b : PadicHodge.OE E) : Qp p) = ((V g).val - 1) a b := by
    rw [← hs]; simp [Matrix.one_apply]; split_ifs <;> simp
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨⟨((V g).val - 1) a b / (p : Qp p), E.div_mem ?_ (natCast_mem E p), ?_⟩, Subtype.ext ?_⟩
  · rw [← hab]; exact (((tm E (V g)).val - 1) a b).2.1
  · rw [norm_div, div_le_one (norm_pos_iff.2 hp)]; exact h1 g hg a b
  · refine hab.trans ?_
    show ((V g).val - 1) a b = (((p : PadicHodge.OE E) * _ : PadicHodge.OE E) : Qp p)
    push_cast
    field_simp

end ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft
